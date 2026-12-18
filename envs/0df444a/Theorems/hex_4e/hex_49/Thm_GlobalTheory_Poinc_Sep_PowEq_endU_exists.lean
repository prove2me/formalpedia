-- Prove2me | Theorems.hex_4e.hex_49.Thm_GlobalTheory_Poinc_Sep_PowEq_endU_exists
-- name    : GlobalTheory.Poinc.Sep.PowEq.endU_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:24:19.200203+00:00
-- url     : https://prove2.me/theorems/4e49ad30-1ffc-579c-a058-349cd7d98435
-- title:
--   Pow Eq: end U exists
-- statement:
--   The Pow Eq construction uses the end U exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationEighthPowerDataEquivariant.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationEighthPowerDataEquivariant.lean#L20-L33

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationEndomorphismOfAdmissibleBase
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianUniformisingEighthPowerIsPowerModelStatement
import Definitions.hex_a7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariantStatement
import Definitions.hex_56.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedEighthPowerEndomorphismActsByIntMatriStatement
import Definitions.hex_7b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEighthPowerDataEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.PowEq

theorem GlobalTheory.Poinc.Sep.PowEq.endU_exists (V₁ : Type) [CommRing V₁] [IsDomain V₁] [IsLocalRing V₁] (hCN : IsCN V₁)
    (D : DegData V₁ (maximalIdeal V₁)) (P : PolAV (Sp (FractionRing V₁))) (G : Over (Sp V₁)) [GrpObj G] [IsCommMonObj G]
    (hG : IsSemiAbelian G) (U : Unif (maximalIdeal V₁) D P G) (aA : P.A ⟶ P.A) (haA : IsMonHom aA) :
    ∃ E : EndU U.toUnifPre, E.aA = aA := by sorry
