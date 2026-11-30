-- Prove2me | Theorems.hex_94.hex_3f.Thm_GlobalTheory_CompanionTheory_KmVolume_conj_mem_Km
-- name    : GlobalTheory.CompanionTheory.KmVolume.conj_mem_Km
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:44:48.301108+00:00
-- url     : https://prove2.me/theorems/943fc3df-2bab-5f4d-9053-e8694a76dfa7
-- title:
--   Km Volume: conj mem Km
-- statement:
--   The Km Volume construction uses the conj mem Km property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleCosetVolumeFormula.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DoubleCosetVolumeFormula.lean#L73-L78

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ae.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SolveUnitriangular
import Definitions.hex_61.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCoweightAntitonePairingSum
import Definitions.hex_9d.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetVolumeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KmVolume
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.KmVolume.conj_mem_Km {N m : ℕ} {p b : GL (Fin N) k} (hp : p ∈ KO k (Fin N)) (hb : b ∈ Zls.Km k N m) :
    p * b * p⁻¹ ∈ Zls.Km k N m := by sorry
