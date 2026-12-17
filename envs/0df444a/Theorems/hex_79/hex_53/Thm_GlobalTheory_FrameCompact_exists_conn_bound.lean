-- Prove2me | Theorems.hex_79.hex_53.Thm_GlobalTheory_FrameCompact_exists_conn_bound
-- name    : GlobalTheory.FrameCompact.exists_conn_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:06.119052+00:00
-- url     : https://prove2.me/theorems/79536ab4-a051-5932-b275-abb3aef23cff
-- title:
--   Frame Compact: exists conn bound
-- statement:
--   The Frame Compact construction uses the exists conn bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivEntryContinuousOn.lean#L37-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FderivEntryContinuousOn.lean#L37-L72

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivEntryContinuousOn
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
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
open scoped ComplexOrder ContDiff
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.FrameCompact
variable {D n : ℕ} {V : Set (Fin D → ℂ)} {F : (Fin D → ℂ) → Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.FrameCompact.exists_conn_bound (hF : IsPosFrame V F) {K : Set (Fin D → ℂ)} (hK : K ⊆ V)
    (hKc : IsCompact K) : ∃ β : ℝ, ∀ z ∈ K, ∀ (ξ : Fin D → ℂ) (a b : Fin n),
      ‖conn F z ξ a b‖ ≤ β * ‖ξ‖ := by sorry
