-- Prove2me | Theorems.hex_66.hex_63.Thm_GlobalTheory_CompanionTheory_MatchPow_conv_sum_sum
-- name    : GlobalTheory.CompanionTheory.MatchPow.conv_sum_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:29:09.824386+00:00
-- url     : https://prove2.me/theorems/66631874-46cf-58fa-84b0-b9f88cad3880
-- title:
--   Match Pow: conv sum sum
-- statement:
--   The Match Pow construction uses the conv sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingTransferOf.lean#L64-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingTransferOf.lean#L64-L92

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open Formalism.UG (qV)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchPow
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem GlobalTheory.CompanionTheory.MatchPow.conv_sum_sum {K L : Subgroup G} (ho : IsOpen (L : Set G)) (hle : L ≤ K) (hidx : L.relIndex K ≠ 0)
    {I J : Type} [Fintype I] [Fintype J] (a : I → ℂ) (f : I → G → ℂ) (b : J → ℂ) (g : J → G → ℂ)
    (hf : ∀ i, IsHecke L (f i)) (hg : ∀ j, IsHecke L (g j)) (y : G) :
    hint K (fun z => (∑ i, a i * f i z) * (∑ j, b j * g j (z⁻¹ * y))) =
      ∑ i, ∑ j, a i * b j * hint K (fun z => f i z * g j (z⁻¹ * y)) := by sorry
