-- Prove2me | Theorems.hex_b1.hex_2a.Thm_GlobalTheory_PDivGroup_omegaMap_frobTwistMap_injective
-- name    : GlobalTheory.PDivGroup.omegaMap_frobTwistMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:57:22.374503+00:00
-- url     : https://prove2.me/theorems/b12a76a4-8d75-5f6e-960a-71798f9ef02d
-- title:
--   PDiv Group: omega Map frob Twist Map injective
-- statement:
--   The PDiv Group construction uses the omega Map frob Twist Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleHomDualExtendsIntegral.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleHomDualExtendsIntegral.lean#L48-L51

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_ed.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaBaseChangeBijectiveOfPEqZero
import Definitions.hex_6b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleHomDualExtendsIntegral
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {G H : PDivGroup p R}

theorem GlobalTheory.PDivGroup.omegaMap_frobTwistMap_injective (hp : (p : R) = 0) (f : G ⟶ H)
    (hf : Function.Bijective (omegaMap _ _ f)) : Function.Injective (omegaMap _ _ (frobTwistMap hp f)) := by sorry
