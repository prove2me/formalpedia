-- Prove2me | Theorems.hex_69.hex_7f.Thm_UpperTheory_V_Ws_Chn_sameAl_ent
-- name    : UpperTheory.V.Ws.Chn.sameAl_ent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:18.931899+00:00
-- url     : https://prove2.me/theorems/697f9a1f-f6ee-5353-88f0-b007d4b2d2cb
-- title:
--   Chn: same Al ent
-- statement:
--   The Chn construction uses the same Al ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ChainBetweenPairs.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ChainBetweenPairs.lean#L66-L68

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] {Φ : Fr O Γ} {a : O →+* k}

theorem UpperTheory.V.Ws.Chn.sameAl_ent {P P' : PD Φ.ι Γ k} (h : Φ.IsRes a P) (h' : Φ.IsRes a P') (hs : Supp nM P.r) (hs' : Supp nM P'.r)
    (e : P.SameAl P') : Ent P.r (-wAl) ↔ Ent P'.r (-wAl) := by sorry
