-- Prove2me | Theorems.hex_9b.hex_70.Thm_P2M_MainStatements_Tam_I_isKM_inv_mul__62177dc96502
-- name    : P2M_MainStatements_Tam_I_isKM_inv_mul__62177dc96502
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T17:40:30.997873+00:00
-- url     : https://prove2.me/theorems/9b703bc6-8911-58d4-9da1-c9ded92b2670
-- title:
--   P2 M Main Statements Tam I is KM inv mul  62177dc96502: P2 M Main Statements Tam I is KM inv mul  62177dc96502
-- statement:
--   The P2 M Main Statements Tam I is KM inv mul  62177dc96502 construction uses the P2 M Main Statements Tam I is KM inv mul  62177dc96502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/InverseMultiplication/IsKMInvMul.lean#L18-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/InverseMultiplication/IsKMInvMul.lean#L18-L49

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_13.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_InverseMultiplication_IsKMInvMul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.Tam MainStatements.Tam.I
open GlobalTheory.UCls.IdxK
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_MainStatements_Tam_I_isKM_inv_mul__62177dc96502 {n M : ℕ} {c : E ≃ₐ[F] E} {G : Matrix (Fin n) (Fin n) E} {L : Set (Fin n → E)}
    {g s : Matrix (Fin n) (Fin n) (RA F E)} (hg : GlobalTheory.UCls.IsKM c G L 1 g) (hs : GlobalTheory.UCls.IsKM c G L 1 s)
    (hgs : ∀ x ∈ GlobalTheory.AdLat.hat F L, ∃ y ∈ GlobalTheory.AdLat.hat F L, g *ᵥ x - s *ᵥ x = M • y) :
    GlobalTheory.UCls.IsKM c G L M (s⁻¹ * g) := by sorry

alias «MainStatements».«Tam».«I».«isKM_inv_mul'» := P2M_MainStatements_Tam_I_isKM_inv_mul__62177dc96502
