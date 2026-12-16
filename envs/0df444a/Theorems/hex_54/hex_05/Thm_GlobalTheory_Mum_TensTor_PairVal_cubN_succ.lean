-- Prove2me | Theorems.hex_54.hex_05.Thm_GlobalTheory_Mum_TensTor_PairVal_cubN_succ
-- name    : GlobalTheory.Mum.TensTor.PairVal.cubN_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:26:48.72403+00:00
-- url     : https://prove2.me/theorems/5405d6b8-8b5a-5095-976f-bd0d74cd08fa
-- title:
--   Pair Val: cub N succ
-- statement:
--   The Pair Val construction uses the cub N succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorTorsionPairingEqProdFactorPairings.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorTorsionPairingEqProdFactorPairings.lean#L16-L18

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_45.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionPairingEqProdFactorPairings
import Theorems.hex_c7.hex_ae.Thm_GlobalTheory_CubeBalance_cubN_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensTor GlobalTheory.Mum.TensTor.PairVal

theorem GlobalTheory.Mum.TensTor.PairVal.cubN_succ {A U : Type} [CommGroup A] [CommGroup U] (θ : A → A → A → U) (k : ℕ) (m x : A) :
    cubN θ (k + 1) 1 m x = cubN θ k 1 m x * θ (m ^ k) m x := by sorry
