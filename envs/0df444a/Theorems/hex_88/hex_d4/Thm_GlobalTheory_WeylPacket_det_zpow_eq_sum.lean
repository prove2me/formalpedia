-- Prove2me | Theorems.hex_88.hex_d4.Thm_GlobalTheory_WeylPacket_det_zpow_eq_sum
-- name    : GlobalTheory.WeylPacket.det_zpow_eq_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:11:30.184487+00:00
-- url     : https://prove2.me/theorems/88d44845-7176-5056-a302-8ae34346069e
-- title:
--   Weyl Packet: det zpow eq sum
-- statement:
--   The Weyl Packet construction uses the det zpow eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDiscreteSeriesCharacterEqWeylCharacter.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinsumDiscreteSeriesCharacterEqWeylCharacter.lean#L42-L48

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_e6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PacketSumSignCastNeZero
import Definitions.hex_4f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignEven
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_40.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDiscreteSeriesCharacterEqWeylCharacter
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WeylPacket

theorem GlobalTheory.WeylPacket.det_zpow_eq_sum {r : ℕ} (a : Fin r → ℂ) (m : Fin r → ℤ) :
    (Matrix.of fun i j : Fin r => a i ^ m j).det =
      ∑ w : Equiv.Perm (Fin r), ((Equiv.Perm.sign w : ℤ) : ℂ) * ∏ i, a i ^ m (w⁻¹ i) := by sorry
