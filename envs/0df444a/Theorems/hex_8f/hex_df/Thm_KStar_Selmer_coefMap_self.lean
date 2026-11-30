-- Prove2me | Theorems.hex_8f.hex_df.Thm_KStar_Selmer_coefMap_self
-- name    : KStar.Selmer.coefMap_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:31.708102+00:00
-- url     : https://prove2.me/theorems/8fdfb8a3-486b-5ee6-8eec-27a9404e0bd6
-- title:
--   Selmer: coef Map self
-- statement:
--   The Selmer construction uses the coef Map self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L58-L61

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {m n m' n' : Type*}

theorem KStar.Selmer.coefMap_self [Fintype n] (Φ : Matrix m n R) : coefMap Φ R = Φ.mulVecLin := by sorry
