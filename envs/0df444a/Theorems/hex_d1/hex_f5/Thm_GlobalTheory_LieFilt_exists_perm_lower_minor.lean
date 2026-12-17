-- Prove2me | Theorems.hex_d1.hex_f5.Thm_GlobalTheory_LieFilt_exists_perm_lower_minor
-- name    : GlobalTheory.LieFilt.exists_perm_lower_minor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:52:55.858387+00:00
-- url     : https://prove2.me/theorems/d1f5b5b6-5027-5103-971f-026604298bfd
-- title:
--   Lie Filt: exists perm lower minor
-- statement:
--   The Lie Filt construction uses the exists perm lower minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedMinorNorms.lean#L75-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedMinorNorms.lean#L75-L136

import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_d3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedMinorNorms
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFilt

theorem GlobalTheory.LieFilt.exists_perm_lower_minor {K : Type} [NormedField K] [IsUltrametricDist K] : ∀ (n : ℕ)
    (M : Matrix (Fin n) (Fin n) K), (∀ i j, ‖M i j‖ ≤ 1) → ‖M.det‖ = 1 →
    ∃ σ : Equiv.Perm (Fin n), ∀ p : Fin n → Prop, (∀ a b, b ≤ a → p a → p b) →
      ‖((M.submatrix σ id).toSquareBlockProp p).det‖ = 1 := by sorry
