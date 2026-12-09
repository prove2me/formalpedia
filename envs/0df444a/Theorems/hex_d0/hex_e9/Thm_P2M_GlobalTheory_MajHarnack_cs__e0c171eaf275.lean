-- Prove2me | Theorems.hex_d0.hex_e9.Thm_P2M_GlobalTheory_MajHarnack_cs__e0c171eaf275
-- name    : P2M_GlobalTheory_MajHarnack_cs__e0c171eaf275
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:16:36.375631+00:00
-- url     : https://prove2.me/theorems/d0e93a38-9b57-5d23-b806-3db4b7ac628f
-- title:
--   P2 M Global Theory Maj Harnack cs  e0c171eaf275: P2 M Global Theory Maj Harnack cs  e0c171eaf275
-- statement:
--   The P2 M Global Theory Maj Harnack cs  e0c171eaf275 construction uses the P2 M Global Theory Maj Harnack cs  e0c171eaf275 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L170-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MajorantHarnackHolomorphicHalfPlane.lean#L170-L173

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem P2M_GlobalTheory_MajHarnack_cs__e0c171eaf275 {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (u v : Fin r → ℂ) :
    ‖X.Hf x τ u v‖ ≤ Real.sqrt (X.maj x τ u) * Real.sqrt (X.maj x τ v) := by sorry

alias «GlobalTheory».«MajHarnack».«cs'» := P2M_GlobalTheory_MajHarnack_cs__e0c171eaf275
