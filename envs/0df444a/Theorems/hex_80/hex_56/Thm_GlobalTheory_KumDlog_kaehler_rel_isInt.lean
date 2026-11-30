-- Prove2me | Theorems.hex_80.hex_56.Thm_GlobalTheory_KumDlog_kaehler_rel_isInt
-- name    : GlobalTheory.KumDlog.kaehler_rel_isInt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:22.3845+00:00
-- url     : https://prove2.me/theorems/80562bf0-9119-4794-9444-3a8faf393f64
-- title:
--   Kum Dlog: kaehler rel is Int
-- statement:
--   The Kum Dlog construction uses the kaehler rel is Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerRelationDerivationModIntegral.lean#L10-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerRelationDerivationModIntegral.lean#L10-L56

import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationDerivationModIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.K5 GlobalTheory.KumDlog
open GlobalTheory GlobalTheory.KumDlog

theorem GlobalTheory.KumDlog.kaehler_rel_isInt (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω]
    (n : ℕ) (ι : On p n →ₐ[O0 p] Ω) (S : Subalgebra (O0 p) Ω) (hS : ∀ x ∈ S, IsInt p x)
    (hι : ∀ x, ι x ∈ S) (D : Ω → Ω) (hD : IsDer S D) (a b c x y z : On p n)
    (hrel : a • KaehlerDifferential.D (O0 p) (On p n) x =
      b • KaehlerDifferential.D (O0 p) (On p n) y + c • KaehlerDifferential.D (O0 p) (On p n) z) :
    IsInt p (ι a * D (ι x) - ι b * D (ι y) - ι c * D (ι z)) := by sorry
