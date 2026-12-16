-- Prove2me | Theorems.hex_b0.hex_bb.Thm_GlobalTheory_KerStab_xiAt_invariant_levC
-- name    : GlobalTheory.KerStab.xiAt_invariant_levC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:39:16.49026+00:00
-- url     : https://prove2.me/theorems/b0bbccce-9580-51ce-a95f-34cc85530cfb
-- title:
--   Ker Stab: xi At invariant lev C
-- statement:
--   The Ker Stab construction uses the xi At invariant lev C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StabilizerFormValueStep.lean#L149-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/StabilizerFormValueStep.lean#L149-L156

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapMemValCTrue
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_a1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DifferentiableSumU
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelTermTargetStabiliserLaw
import Definitions.hex_97.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLaw
import Definitions.hex_70.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldRamificationIdxInEqOne
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberBadPrimesNoConjugatePair
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryStabiliserSelfDualLatticeNormOne
import Definitions.hex_7f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerFormValueStep
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerStab
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw GlobalTheory.Mem.Col2
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}

theorem GlobalTheory.KerStab.xiAt_invariant_levC (hPr : Pr.Ok) (hL : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < R.m) (b : Idx sel mu L i)
    (b' : Idx sel mu L (i + 1)) (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1)) (x z : HomE X.E (R.N i) (R.N (i + 1)))
    (hz : z ∈ mulLat (levC sel mu cst u) (homAt (Sall sel mu u) p.1.1.deco.1.N p'.1.1.deco.1.N)) :
    xiAt Ch sel mu cst L u i b b' p p' (x + z) = xiAt Ch sel mu cst L u i b b' p p' x := by sorry
