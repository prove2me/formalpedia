-- Prove2me | Theorems.hex_a4.hex_0e.Thm_P2M_GlobalTheory_UPel_HT_Hecke_PullInj_transl_axis__9939775b7ff9
-- name    : P2M_GlobalTheory_UPel_HT_Hecke_PullInj_transl_axis__9939775b7ff9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T22:42:21.93956+00:00
-- url     : https://prove2.me/theorems/a40e0e66-6fae-4973-9c03-958dae202862
-- title:
--   P2 M Global Theory UPel HT Hecke Pull Inj transl axis  9939775b7ff9: P2 M Global Theory UPel HT Hecke Pull Inj transl axis  9939775b7ff9
-- statement:
--   The P2 M Global Theory UPel HT Hecke Pull Inj transl axis  9939775b7ff9 construction uses the P2 M Global Theory UPel HT Hecke Pull Inj transl axis  9939775b7ff9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpSchemeMonHomSquareLiftOneRight.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrpSchemeMonHomSquareLiftOneRight.lean#L66-L71

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_cc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCover
import Definitions.hex_5c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDescentSymmetricLinearisedBundle
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpSchemeMonHomSquareLiftOneRight
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.PullInj
variable {S : Scheme.{0}}

theorem P2M_GlobalTheory_UPel_HT_Hecke_PullInj_transl_axis__9939775b7ff9 (A : Over S) [GrpObj A] [IsCommMonObj A] (h : 𝟙_ (Over S) ⟶ A) :
    lift (𝟙 A) (1 : A ⟶ A) ≫ transl (lift h (1 : 𝟙_ (Over S) ⟶ A) : 𝟙_ (Over S) ⟶ G2 A) =
      transl h ≫ lift (𝟙 A) (1 : A ⟶ A) := by sorry

alias «GlobalTheory».«UPel».«HT».«Hecke».«PullInj».«transl_axis₂» := P2M_GlobalTheory_UPel_HT_Hecke_PullInj_transl_axis__9939775b7ff9
