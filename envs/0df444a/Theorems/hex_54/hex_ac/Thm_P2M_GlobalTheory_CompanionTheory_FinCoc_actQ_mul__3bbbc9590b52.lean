-- Prove2me | Theorems.hex_54.hex_ac.Thm_P2M_GlobalTheory_CompanionTheory_FinCoc_actQ_mul__3bbbc9590b52
-- name    : P2M_GlobalTheory_CompanionTheory_FinCoc_actQ_mul__3bbbc9590b52
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:09:34.170054+00:00
-- url     : https://prove2.me/theorems/54ac2f21-00a6-54d9-b198-c9ca7ec32a1a
-- title:
--   P2 M Global Theory Companion Theory Fin Coc act Q mul  3bbbc9590b52: P2 M Global Theory Companion Theory Fin Coc act Q mul  3bbbc9590b52
-- statement:
--   The P2 M Global Theory Companion Theory Fin Coc act Q mul  3bbbc9590b52 construction uses the P2 M Global Theory Companion Theory Fin Coc act Q mul  3bbbc9590b52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ActQIsLocallyConstant.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/NonGaloisProofs/ActQIsLocallyConstant.lean#L25-L32

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_d6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ActQIsLocallyConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinCoc
variable {G LL O V : Type} [Group G] [Field LL] [CommRing O] [Algebra O LL] [AddCommGroup V] [Module LL V]
  [Module O V] [IsScalarTower O LL V] {ρ : Representation LL G V}

theorem P2M_GlobalTheory_CompanionTheory_FinCoc_actQ_mul__3bbbc9590b52 (L : Lattice (O := O) ρ) (I : Submodule O ↥L.T) (hI : StableSub L I) (g h : G)
    (m : ↥L.T ⧸ I) : actQ L I hI (g * h) m = actQ L I hI g (actQ L I hI h m) := by sorry

alias «GlobalTheory».«CompanionTheory».«FinCoc».«actQ_mul'» := P2M_GlobalTheory_CompanionTheory_FinCoc_actQ_mul__3bbbc9590b52
