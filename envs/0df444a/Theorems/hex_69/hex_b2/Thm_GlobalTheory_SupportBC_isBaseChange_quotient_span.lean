-- Prove2me | Theorems.hex_69.hex_b2.Thm_GlobalTheory_SupportBC_isBaseChange_quotient_span
-- name    : GlobalTheory.SupportBC.isBaseChange_quotient_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:13:28.128568+00:00
-- url     : https://prove2.me/theorems/69b246e6-58dc-400f-a573-3183e0ee70ad
-- title:
--   Support BC: is Base Change quotient span
-- statement:
--   The Support BC construction uses the is Base Change quotient span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientSpanIffOfIsPushout.lean#L39-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSupportQuotientSpanIffOfIsPushout.lean#L39-L71

import Mathlib
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientIff
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushout
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits TensorProduct
open GlobalTheory GlobalTheory.SupportBC

theorem GlobalTheory.SupportBC.isBaseChange_quotient_span {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R R' S'] [IsScalarTower R S S'] [Algebra.IsPushout R R' S S']
    {ι : Type*} (s : ι → S) :
    ∃ l : (S ⧸ Submodule.span R (Set.range s)) →ₗ[R]
        (S' ⧸ Submodule.span R' (Set.range fun i => algebraMap S S' (s i))), IsBaseChange R' l := by sorry
