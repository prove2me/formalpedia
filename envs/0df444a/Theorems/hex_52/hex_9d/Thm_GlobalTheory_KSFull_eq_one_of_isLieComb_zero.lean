-- Prove2me | Theorems.hex_52.hex_9d.Thm_GlobalTheory_KSFull_eq_one_of_isLieComb_zero
-- name    : GlobalTheory.KSFull.eq_one_of_isLieComb_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T01:09:58.856725+00:00
-- url     : https://prove2.me/theorems/529d1b02-5789-549c-9755-9cabc7314c21
-- title:
--   KSFull: eq one of is Lie Comb zero
-- statement:
--   The KSFull construction uses the eq one of is Lie Comb zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupLiftKodairaSpencerZero.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGroupLiftKodairaSpencerZero.lean#L36-L41

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_60.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRowDualEigenvectorMemSpanField
import Definitions.hex_f9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeField
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullbackStatement
import Definitions.hex_9b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationCrystalFormPerfectSelfAnnihilaStatement
import Definitions.hex_8a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationCrystalFormAdjointConjActionStatement
import Definitions.hex_6a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameTangentVectorsOfIsGrpPullbackStatement
import Definitions.hex_66.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameLiftsBasisDeRhamHomologyModHodgeFiltrationStatement
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKodairaSpencerValueEndomorphismLiftStatement
import Definitions.hex_0e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentGroupPullbackEpsilonLiftStatement
import Definitions.hex_1d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupLiftKodairaSpencerZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj GlobalTheory.DeRham GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSFull

theorem GlobalTheory.KSFull.eq_one_of_isLieComb_zero {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A] {n : ℕ}
    {v : Fin n → (epsR R ⟶ A)} (hv : ∀ i, IsTangent (v i)) {w : epsR R ⟶ A}
    (h : IsLieComb (fun _ => (0 : R)) v w) : w = 1 := by sorry
