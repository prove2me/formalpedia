-- Prove2me | Theorems.hex_8b.hex_48.Thm_GlobalTheory_OmCmpProof_ht_le_of_induces
-- name    : GlobalTheory.OmCmpProof.ht_le_of_induces
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:40:24.381148+00:00
-- url     : https://prove2.me/theorems/8b485a85-59ee-5677-97a7-3fcb22a5bc36
-- title:
--   Om Cmp Proof: ht le of induces
-- statement:
--   The Om Cmp Proof construction uses the ht le of induces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaComparisonStatement.lean#L29-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaComparisonStatement.lean#L29-L47

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_7f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootHeightLeAbelianHeight
import Definitions.hex_ed.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedBasePt
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_5a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightDualAndLinearCombStatement
import Definitions.hex_7c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricFinitelyManyPlacesStatement
import Definitions.hex_9d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPointStatement
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_81.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorDetOmegaSymSumStatement
import Definitions.hex_72.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierRatioLocalNormStatement
import Definitions.hex_a6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierLogHeightFormulaStatement
import Definitions.hex_2f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaComparisonStatement
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OmCmpProof

theorem GlobalTheory.OmCmpProof.ht_le_of_induces (hE : GlobalTheory.Published.ArExists) {D : D7} (O : Setup D) (hO : O.Core) (c : O.s.Comp)
    (W : O.LatModel ∅ c) (A : Adl (cxSt D.what₂.LL) (O.var c)) (L : GlobalTheory.HermLB W.V.p) (hA : ((A.n : ℕ) : ℝ) = 1)
    (hR : W.V.Induces A L 1) :
    ∃ C : ℝ, ∀ b : (O.var c).X, IsClosed ({b} : Set (O.var c).X) → |A.ht b| ≤ C * (|(O.met.ab c).ht b| + 1) := by sorry
