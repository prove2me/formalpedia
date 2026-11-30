-- Prove2me | Theorems.hex_bf.hex_73.Thm_LateralTheory_KummerTheory_NatLESPf_exact_transport
-- name    : LateralTheory.KummerTheory.NatLESPf.exact_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:57.522745+00:00
-- url     : https://prove2.me/theorems/bf733878-844f-56ec-b858-b5936e492df1
-- title:
--   Nat LESPf: exact transport
-- statement:
--   The Nat LESPf construction uses the exact transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NatLESPf.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/NatLESPf.lean#L9-L24

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_91.Def_Development_EtaleCohomology_KummerTheory_NatLESPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex Pretriangulated GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.NatLESPf
open LateralTheory.KummerTheory.BockCut

theorem LateralTheory.KummerTheory.NatLESPf.exact_transport {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (eA : A ≃+ A') (eB : B ≃+ B') (eC : C ≃+ C')
    (f : A → B) (g : B → C) (f' : A' → B') (g' : B' → C')
    (hf : ∀ x, eB (f x) = f' (eA x)) (hg : ∀ x, eC (g x) = g' (eB x)) (h : Function.Exact f' g') :
    Function.Exact f g := by sorry
