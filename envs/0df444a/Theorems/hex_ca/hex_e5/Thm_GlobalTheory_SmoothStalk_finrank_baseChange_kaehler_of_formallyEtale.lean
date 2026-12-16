-- Prove2me | Theorems.hex_ca.hex_e5.Thm_GlobalTheory_SmoothStalk_finrank_baseChange_kaehler_of_formallyEtale
-- name    : GlobalTheory.SmoothStalk.finrank_baseChange_kaehler_of_formallyEtale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:50:55.515034+00:00
-- url     : https://prove2.me/theorems/cae5a1db-e0b0-5db6-8448-f89271e8e802
-- title:
--   Smooth Stalk: finrank base Change kaehler of formally Etale
-- statement:
--   The Smooth Stalk construction uses the finrank base Change kaehler of formally Etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKaehlerResidueField.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankKaehlerResidueField.lean#L12-L19

import Mathlib
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_68.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAffineOpenFinitePresentationStalkKaehlerFr
import Definitions.hex_fc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKaehlerResidueField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LogPair
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.SmoothStalk

theorem GlobalTheory.SmoothStalk.finrank_baseChange_kaehler_of_formallyEtale {k B A K : Type} [Field k] [CommRing B] [CommRing A] [Field K]
    [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A] [Algebra A K] [Algebra B K]
    [IsScalarTower B A K] [Algebra.FormallyEtale B A] [Module.Free A Ω[A⁄k]] [Module.Finite A Ω[A⁄k]] [Nontrivial A] :
    Module.finrank K (K ⊗[B] Ω[B⁄k]) = Module.finrank A Ω[A⁄k] := by sorry
