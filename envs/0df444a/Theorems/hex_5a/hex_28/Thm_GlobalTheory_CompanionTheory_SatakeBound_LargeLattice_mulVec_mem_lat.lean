-- Prove2me | Theorems.hex_5a.hex_28.Thm_GlobalTheory_CompanionTheory_SatakeBound_LargeLattice_mulVec_mem_lat
-- name    : GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.mulVec_mem_lat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:51:58.882166+00:00
-- url     : https://prove2.me/theorems/5a28d84e-328f-5bef-9184-5e533b7755eb
-- title:
--   Large Lattice: mul Vec mem lat
-- statement:
--   The Large Lattice construction uses the mul Vec mem lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ValuationLtOneOfDiv.lean#L48-L51

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_1a.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound GlobalTheory.CompanionTheory.SatakeBound.LargeLattice
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.SatakeBound.LargeLattice.mulVec_mem_lat {m M : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : ∀ i j, A i j ∈ 𝒪[F])
    {x : Fin m → F} (hx : x ∈ lat F m M) : A *ᵥ x ∈ lat F m M := by sorry
