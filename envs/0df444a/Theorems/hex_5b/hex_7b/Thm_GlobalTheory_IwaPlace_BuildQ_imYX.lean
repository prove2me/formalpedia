-- Prove2me | Theorems.hex_5b.hex_7b.Thm_GlobalTheory_IwaPlace_BuildQ_imYX
-- name    : GlobalTheory.IwaPlace.BuildQ.imYX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:16:03.253481+00:00
-- url     : https://prove2.me/theorems/5b7bb276-bd9c-5277-b89b-b3e1acb78363
-- title:
--   Build Q: im YX
-- statement:
--   The Build Q construction uses the im YX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L99-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L99-L111

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_38.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitarySupportedAtPlaceOfDualIsotropicFram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.BuildQ
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
set_option maxHeartbeats 1000000

theorem GlobalTheory.IwaPlace.BuildQ.imYX {ε : AE D} (hεε : ε * ε = ε) (hεc : cA D ε = ε) {α β : Fin ρ → AE D} (hαε : ∀ i, ε * α i = α i)
    (hαβ : ∀ i, α i * β i = ε) {b : Mx D ρ ρ} (hb : ε • b = b) {c' : Mx D S.rank ρ} (hc : ε • c' = c')
    (H1 : adj c' ⬝ (gA S ⬝ (d.jX ⬝ b)) = ε • (1 : Mx D ρ ρ)) :
    adj (c' ⬝ Matrix.diagonal (fun i => cA D (α i)) + (1 - ε) • d.jY) ⬝
      (gA S ⬝ (d.jX ⬝ (b ⬝ Matrix.diagonal β + (1 - ε) • (1 : Mx D ρ ρ)))) = 1 := by sorry
