-- Prove2me | Theorems.hex_74.hex_b7.Thm_GlobalTheory_WeilHomGen_exists_chars
-- name    : GlobalTheory.WeilHomGen.exists_chars
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:31:45.873026+00:00
-- url     : https://prove2.me/theorems/74b741c1-64ab-5e33-ba0e-0927c066f704
-- title:
--   Weil Hom Gen: exists chars
-- statement:
--   The Weil Hom Gen construction uses the exists chars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomomorphismResult.lean#L23-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomomorphismResult.lean#L23-L71

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_a6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismResult
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HtGen GlobalTheory.HalfGeo
open MonObj
open GlobalTheory GlobalTheory.WeilHomGen
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.WeilHomGen.exists_chars {G T K : Type} [CommGroup G] [CommGroup T] [Field K] {q : ℕ} (hq : q ≠ 0) (R : G → G → Kˣ → Prop)
    (hex : ∀ x y, x ^ q = 1 → y ^ q = 1 → ∃! c, R x y c)
    (hmul : ∀ x x' y c c', R x y c → R x' y c' → R (x * x') y (c * c'))
    (e : T →* G) (he : ∀ t, e t ^ q = 1) (hinj : Function.Injective e) (hsurj : ∀ g, g ^ q = 1 → ∃ t, e t = g)
    {N : ℕ} (s : Fin N → G) (ζ : Kˣ) (B : Matrix (Fin N) (Fin N) ℤ) (hζ : IsPrimitiveRoot ζ q) (hB : IsUnit B.det)
    (hs : ∀ m, s m ^ q = 1) (hG : ∀ m m', R (s m) (s m') (ζ ^ B m m'))
    (hgen : ∀ a : G, a ^ q = 1 → ∃ n : Fin N → ℕ, a = ∏ m, s m ^ n m) :
    ∃ χ : Fin N → (T →* Kˣ), (∀ m t, R (e t) (s m) (χ m t)) ∧
      ∀ χ' : T →* Kˣ, ∃ n : Fin N → ℕ, χ' = ∏ m, χ m ^ n m := by sorry
