-- Prove2me | Theorems.hex_8a.hex_a4.Thm_GlobalTheory_TwFac_val_tau_psi_zero
-- name    : GlobalTheory.TwFac.val_tau_psi_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:01.895275+00:00
-- url     : https://prove2.me/theorems/8aa49fc7-c104-58e5-83ee-e105559bb002
-- title:
--   Tw Fac: val tau psi zero
-- statement:
--   The Tw Fac construction uses the val tau psi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSectionRelatedAtZeroShift.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedSectionRelatedAtZeroShift.lean#L22-L40

import Mathlib
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Definitions.hex_d0.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroAt
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedFactorExistsUniqueConstMulIntegralGeneratStatement
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_37.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedSectionRelatedAtZeroShift
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi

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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.TwFam
open GlobalTheory GlobalTheory.TwFac

theorem GlobalTheory.TwFac.val_tau_psi_zero {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} (hB : D.TauBimult)
    (z : (TF (R := R) (FractionRing R)).left) (J) (hJ : Good D.P.L z J) :
    val (D.tau 0 0) (jFK (R := R) (FractionRing R)) z J = 1 ∧
      val (D.psi 0) (jFK (R := R) (FractionRing R)) z J * val D.rigK (jFK (R := R) (FractionRing R)) z J = 1 := by sorry
