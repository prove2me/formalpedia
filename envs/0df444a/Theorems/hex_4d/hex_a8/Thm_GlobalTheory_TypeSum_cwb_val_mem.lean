-- Prove2me | Theorems.hex_4d.hex_a8.Thm_GlobalTheory_TypeSum_cwb_val_mem
-- name    : GlobalTheory.TypeSum.cwb_val_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:09:15.688154+00:00
-- url     : https://prove2.me/theorems/4da8b2be-ce70-5cb5-9d10-1f35160d7590
-- title:
--   Type Sum: cwb val mem
-- statement:
--   The Type Sum construction uses the cwb val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CasselmanWallachExtensionBanachTarget.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CasselmanWallachExtensionBanachTarget.lean#L17-L20

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermitianJmBracket
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_a0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRepStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CasselmanWallachExtensionBanachTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.TypeSum.cwb_val_mem (l : List (lie (Jm ε))) : ∀ X ∈ l.map Subtype.val, X ∈ lieSet ε := by sorry
