-- Prove2me | Theorems.hex_81.hex_5d.Thm_GlobalTheory_UInj_onTorus_comp
-- name    : GlobalTheory.UInj.onTorus_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:51:53.474253+00:00
-- url     : https://prove2.me/theorems/815dac53-6960-5e33-80e3-73633b98ffad
-- title:
--   UInj: on Torus comp
-- statement:
--   The UInj construction uses the on Torus comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnTorusComp.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnTorusComp.lean#L74-L83

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_7c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoTraitUniformisationsMatchingData
import Definitions.hex_2a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbacksMatchTorsionPairs
import Definitions.hex_eb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbackDvrTorsionPoints
import Definitions.hex_d2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHomExtensionOfIsOpenImmersion
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_d0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionRigidOverModuliFieldPointStatement
import Definitions.hex_45.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnTorusComp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon GlobalTheory.PolDeg GlobalTheory.TInj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.UInj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.UInj.onTorus_comp {R : Type} [CommRing R] [IsDomain R] {J : Ideal R} {Da Db Dc : DegData R J}
    {Aa Ab Ac : PolAV (Sp (FractionRing R))} {Ga Gb Gc : Over (Sp R)}
    [GrpObj Ga] [IsCommMonObj Ga] [GrpObj Gb] [IsCommMonObj Gb] [GrpObj Gc] [IsCommMonObj Gc]
    {Ua : UnifPre J Da Aa Ga} {Ub : UnifPre J Db Ab Gb} {Uc : UnifPre J Dc Ac Gc} {f : Ga ⟶ Gb} {g : Gb ⟶ Gc} {k k'}
    (hf : OnTorus Ua Ub f k) (hg : OnTorus Ub Uc g k') : OnTorus Ua Uc (f ≫ g) (fun χ => k (k' χ)) := by sorry
