-- Prove2me | Theorems.hex_aa.hex_5e.Thm_GlobalTheory_FibreUnram_isReduced_adicCompletion_quotient
-- name    : GlobalTheory.FibreUnram.isReduced_adicCompletion_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:27:19.239776+00:00
-- url     : https://prove2.me/theorems/aa5e0d9e-81f9-5542-a480-ff6be559cd79
-- title:
--   Fibre Unram: is Reduced adic Completion quotient
-- statement:
--   The Fibre Unram construction uses the is Reduced adic Completion quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightOnePrimeEtaleStalkComap.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeightOnePrimeEtaleStalkComap.lean#L20-L48

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionQuotientRingEquiv
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionReducedOfJacobson
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_8c.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaleCompletionOfDimOneNormal
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdicCompletionLiftStatement
import Definitions.hex_12.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteCompleteStatement
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfCompletionFlatStatement
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedOfResidueStatement
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOneComapMinimalStatement
import Definitions.hex_22.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedIdealMapMaximalStatement
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeightOnePrimeEtaleStalkComap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.FibreUnram

theorem GlobalTheory.FibreUnram.isReduced_adicCompletion_quotient {A : Type} [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A]
    (q : Ideal A) [q.IsPrime] :
    IsReduced (AdicCompletion (maximalIdeal A) A ⧸ q.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) := by sorry
