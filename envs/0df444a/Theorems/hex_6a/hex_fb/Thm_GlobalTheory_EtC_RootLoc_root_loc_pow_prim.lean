-- Prove2me | Theorems.hex_6a.hex_fb.Thm_GlobalTheory_EtC_RootLoc_root_loc_pow_prim
-- name    : GlobalTheory.EtC.RootLoc.root_loc_pow_prim
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:35:48.927018+00:00
-- url     : https://prove2.me/theorems/6afbf46a-48c6-5aec-b071-8971acfd711f
-- title:
--   Root Loc: root loc pow prim
-- statement:
--   The Root Loc construction uses the root loc pow prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootOfUnityEtaleLocallyPowPrimitiveRoot.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootOfUnityEtaleLocallyPowPrimitiveRoot.lean#L9-L21

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnity
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_3e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfUnityEtaleLocallyPowPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RootLoc

theorem GlobalTheory.EtC.RootLoc.root_loc_pow_prim : ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → ∀ ω : (Γ(U, ⊤))ˣ, ω ^ q = 1 →
    Loc U fun V g => ∃ (ζ : Prim q Γ(V, ⊤)) (a : ℕ), (Units.map g.appTop.hom.toMonoidHom ω : Γ(V, ⊤)) = ζ.1 ^ a := by sorry
