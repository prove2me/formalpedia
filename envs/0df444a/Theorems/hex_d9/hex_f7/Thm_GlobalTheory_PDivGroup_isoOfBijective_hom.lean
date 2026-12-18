-- Prove2me | Theorems.hex_d9.hex_f7.Thm_GlobalTheory_PDivGroup_isoOfBijective_hom
-- name    : GlobalTheory.PDivGroup.isoOfBijective_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:37:43.108497+00:00
-- url     : https://prove2.me/theorems/d9f7c408-ccd2-56a1-b6fa-1259f163b983
-- title:
--   PDiv Group: iso Of Bijective hom
-- statement:
--   The PDiv Group construction uses the iso Of Bijective hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationWeilPairingEq.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPolarizationWeilPairingEq.lean#L39-L40

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_6f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationTorsionTower
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationWeilPairingEq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open scoped TensorProduct
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PDivGroup

theorem GlobalTheory.PDivGroup.isoOfBijective_hom {p : ℕ} {O : Type} [CommRing O] {G H : PDivGroup p O} (f : G ⟶ H)
    (hf : ∀ n, Function.Bijective (f.app n)) : (isoOfBijective f hf).hom = f := by sorry

attribute [defeq] GlobalTheory.PDivGroup.isoOfBijective_hom
