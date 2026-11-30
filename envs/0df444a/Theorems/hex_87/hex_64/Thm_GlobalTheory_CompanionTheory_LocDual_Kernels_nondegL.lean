-- Prove2me | Theorems.hex_87.hex_64.Thm_GlobalTheory_CompanionTheory_LocDual_Kernels_nondegL
-- name    : GlobalTheory.CompanionTheory.LocDual.Kernels.nondegL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:02:54.390181+00:00
-- url     : https://prove2.me/theorems/87647cad-6289-5e51-b95a-8be3d8066c1e
-- title:
--   Kernels: nondeg L
-- statement:
--   The Kernels construction uses the nondeg L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsFinsetSep.lean#L182-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ExistsFinsetSep.lean#L182-L189

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Kernels

theorem GlobalTheory.CompanionTheory.LocDual.Kernels.nondegL : ∀ (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l), DualD ((D.loc l).PD K) →
    CobLO ((D.loc l).PD K) → NondegL ((D.loc l).PD K) := by sorry
