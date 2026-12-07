-- Prove2me | Theorems.hex_4b.hex_e9.Thm_GlobalTheory_CompanionTheory_EGlue_FactorLimProof_multiset_eq_of_prod_shift
-- name    : GlobalTheory.CompanionTheory.EGlue.FactorLimProof.multiset_eq_of_prod_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:39:14.626664+00:00
-- url     : https://prove2.me/theorems/4be95714-bc8b-5b74-b95e-1171ba58041a
-- title:
--   Factor Lim Proof: multiset eq of prod shift
-- statement:
--   The Factor Lim Proof construction uses the multiset eq of prod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLimit.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorLimit.lean#L12-L14

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_dc.hex_40.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultisetSeparation
import Definitions.hex_e6.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorLimit
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory.CompanionTheory.EGlue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.FactorLimProof

theorem GlobalTheory.CompanionTheory.EGlue.FactorLimProof.multiset_eq_of_prod_shift {m m' : Multiset ℂ}
    (h : ∀ u : ℂ, (m.map (u + ·)).prod = (m'.map (u + ·)).prod) : m = m' := by sorry
