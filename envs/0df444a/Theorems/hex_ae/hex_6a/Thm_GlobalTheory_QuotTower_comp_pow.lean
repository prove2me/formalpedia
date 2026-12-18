-- Prove2me | Theorems.hex_ae.hex_6a.Thm_GlobalTheory_QuotTower_comp_pow
-- name    : GlobalTheory.QuotTower.comp_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:18:25.758425+00:00
-- url     : https://prove2.me/theorems/ae6a464f-ff45-5e22-97d7-079c7bb52f5e
-- title:
--   Quot Tower: comp pow
-- statement:
--   The Quot Tower construction uses the comp pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPNFaithfullyFlat.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulPNFaithfullyFlat.lean#L29-L33

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPFlat
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_34.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPNFaithfullyFlat
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow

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

theorem GlobalTheory.QuotTower.comp_pow {A X Y : Over (Sp R)} [GrpObj A] (f : X ⟶ Y) (g : Y ⟶ A) (k : ℕ) :
    f ≫ g ^ k = (f ≫ g) ^ k := by sorry
