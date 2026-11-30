-- Prove2me | Theorems.hex_b1.hex_88.Thm_P2M_LateralTheory_KummerTheory_ExIsoPf_coneEx__41a3a0989507
-- name    : P2M_LateralTheory_KummerTheory_ExIsoPf_coneEx__41a3a0989507
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:34:14.730069+00:00
-- url     : https://prove2.me/theorems/b188460d-f10d-5640-b702-936668b565d9
-- title:
--   P2 M Lateral Theory Kummer Theory Ex Iso Pf cone Ex  41a3a0989507: P2 M Lateral Theory Kummer Theory Ex Iso Pf cone Ex  41a3a0989507
-- statement:
--   The P2 M Lateral Theory Kummer Theory Ex Iso Pf cone Ex  41a3a0989507 construction uses the P2 M Lateral Theory Kummer Theory Ex Iso Pf cone Ex  41a3a0989507 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ExIsoPf.lean#L19-L24

import Definitions.hex_9c.hex_e6.Def_Development_EtaleCohomology_KummerTheory_LHCutGlue
import Definitions.hex_a4.hex_29.Def_Development_EtaleCohomology_KummerTheory_ExIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ExIsoPf
variable {Λ : Type} [CommRing Λ]

theorem P2M_LateralTheory_KummerTheory_ExIsoPf_coneEx__41a3a0989507 {I J K : Cx Λ} {X S : Scheme.{0}} {r : ℕ → ℕ} {M : ℕ} {μ : Pair I J K} {p : X ⟶ S}
    {γ : ∀ a : ℕ, Fin (r a) → Sec (I.X (a : ℤ)) X} {N : ℕ} {j : ℤ} {U : Over S}
    (h : ConeEx M μ p γ N j U) (j₀ : ℤ) (hj : j₀ + 1 = j) (x : Cone J K p r M j U)
    (hx : cD μ p γ j (j + 1) rfl U x = 0) : ∃ y : Cone J K p r M j₀ U, cD μ p γ j₀ j hj U y = N • x := by sorry

alias «LateralTheory».«KummerTheory».«ExIsoPf».«coneEx'» := P2M_LateralTheory_KummerTheory_ExIsoPf_coneEx__41a3a0989507
