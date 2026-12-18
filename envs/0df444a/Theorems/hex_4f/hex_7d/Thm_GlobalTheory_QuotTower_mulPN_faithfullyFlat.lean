-- Prove2me | Theorems.hex_4f.hex_7d.Thm_GlobalTheory_QuotTower_mulPN_faithfullyFlat
-- name    : GlobalTheory.QuotTower.mulPN_faithfullyFlat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:19:24.471897+00:00
-- url     : https://prove2.me/theorems/4f7d886c-2f00-5a6f-aa28-205d278e9cca
-- title:
--   Quot Tower: mul PN faithfully Flat
-- statement:
--   The Quot Tower construction uses the mul PN faithfully Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPNFaithfullyFlat.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPNFaithfullyFlat.lean#L51-L55

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPFlat
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_34.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPNFaithfullyFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuotTower
open scoped TensorProduct
variable {p : ℕ} {R : Type} [CommRing R]
variable {G H : PDivGroup p R} {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.QuotTower.mulPN_faithfullyFlat (G : PDivGroup p R) (n k : ℕ) :
    ((mulPN G n k : G.A n →ₐ[R] G.A (n + k)) : G.A n →+* G.A (n + k)).FaithfullyFlat := by sorry
