-- Prove2me | Theorems.hex_a2.hex_95.Thm_GlobalTheory_IrredAverage_continuousOn_Dw
-- name    : GlobalTheory.IrredAverage.continuousOn_Dw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:42:03.07377+00:00
-- url     : https://prove2.me/theorems/a2952599-ba9b-54f9-913e-ca8835d7067a
-- title:
--   Irred Average: continuous On Dw
-- statement:
--   The Irred Average construction uses the continuous On Dw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KAverageSmoothFunctional.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KAverageSmoothFunctional.lean#L30-L34

import Mathlib
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAverageSmoothFunctional
import Theorems.hex_6e.hex_7d.Thm_GlobalTheory_TypeSum_Std_continuousOn_Dw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.IrredAverage
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}

theorem GlobalTheory.IrredAverage.continuousOn_Dw (hσ : IsURepOn (UJset ε) σ) (hi : IsIrredOn (UJset ε) σ) {l : List (Mx n)}
    (hl : ∀ X ∈ l, X ∈ lieSet ε) {w : H} (hw : Sm ε σ w) :
    ContinuousOn (fun g => Dw σ l (σ g w)) (UJset ε) := by sorry
