-- Prove2me | Theorems.hex_53.hex_8f.Thm_GlobalTheory_OrdPull_sum_ord_inertiaDeg
-- name    : GlobalTheory.OrdPull.sum_ord_inertiaDeg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:58:33.556487+00:00
-- url     : https://prove2.me/theorems/538ffd56-6e93-5bfa-926f-fe60646198a3
-- title:
--   Ord Pull: sum ord inertia Deg
-- statement:
--   The Ord Pull construction uses the sum ord inertia Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSchemeOrdPullbackResidueDegreeCodimOne.lean#L78-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSchemeOrdPullbackResidueDegreeCodimOne.lean#L78-L138

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_d7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericallyFiniteFiniteNearCodimOnePointStatement
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdMulInertiaDegEqFinrankMulOrdStatement
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeEqInertiaDegAffineChartStatement
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaDegBotEqFinrankFiniteDomainStatement
import Definitions.hex_51.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSchemeOrdPullbackResidueDegreeCodimOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.OrdPull

theorem GlobalTheory.OrdPull.sum_ord_inertiaDeg (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] (hi : Function.Injective (algebraMap R S)) (p : Ideal R) [p.IsPrime]
    (hp : p.height = 1) (a : R) (ha : a ≠ 0) :
    ∑ᶠ q ∈ {q : PrimeSpectrum S | q.asIdeal.comap (algebraMap R S) = p},
      ((Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap S _ (algebraMap R S a))).toNat : ℤ) *
        (q.asIdeal.inertiaDeg R : ℤ) =
      (Module.finrank R S : ℤ) * ((Ring.ord (Localization.AtPrime p) (algebraMap R _ a)).toNat : ℤ) := by sorry
