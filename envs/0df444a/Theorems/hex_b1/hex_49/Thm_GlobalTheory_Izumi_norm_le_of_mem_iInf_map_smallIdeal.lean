-- Prove2me | Theorems.hex_b1.hex_49.Thm_GlobalTheory_Izumi_norm_le_of_mem_iInf_map_smallIdeal
-- name    : GlobalTheory.Izumi.norm_le_of_mem_iInf_map_smallIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:29:10.810707+00:00
-- url     : https://prove2.me/theorems/b149c8c9-2282-543b-b9e2-09ab983c357b
-- title:
--   Izumi: norm le of mem i Inf map small Ideal
-- statement:
--   The Izumi construction uses the norm le of mem i Inf map small Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IInfIzumiSmallValueIdealMapLeSpan.lean#L41-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IInfIzumiSmallValueIdealMapLeSpan.lean#L41-L109

import Definitions.hex_ce.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeSpanSupPow
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_d8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroClassicalPointOfLocalHomAvoidingStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDominatingLocalDomainEqMulMaximalStatement
import Definitions.hex_63.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomPadicAlgClNeZeroStatement
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingEssFiniteTypeIntStatement
import Definitions.hex_db.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelLocalRingResidueFieldFiniteOfClosedPointStatement
import Definitions.hex_1f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IInfIzumiSmallValueIdealMapLeSpan
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
open GlobalTheory.Izumi
noncomputable section
open GlobalTheory GlobalTheory.Izumi

theorem GlobalTheory.Izumi.norm_le_of_mem_iInf_map_smallIdeal : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (M : RatModel o Ω) (U : M.Z.Opens) (x : M.Z) (f : Ω) (p : ℕ) [Fact p.Prime] (y : Sp (OO p) ⟶ M.Z), M.Cen U x y → ∀ ψ : AdicCompletion (maximalIdeal (M.O x)) (M.O x) →+* PadicAlgCl p, (∀ g, ‖ψ g‖ ≤ 1) → (∀ a : M.O x, ψ (algebraMap (M.O x) (AdicCompletion (maximalIdeal (M.O x)) (M.O x)) a) = M.val (gPt p ≫ y) a) → ∀ G ∈ ⨅ N, (smallIdeal M U x f N).map (algebraMap (M.O x) (AdicCompletion (maximalIdeal (M.O x)) (M.O x))), ‖ψ G‖ ≤ ‖M.val (gPt p ≫ y) f‖ := by sorry
