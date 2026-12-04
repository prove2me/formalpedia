-- Prove2me | Theorems.hex_4e.hex_09.Thm_GlobalTheory_HAtBasis_isLattice_of_basisAt
-- name    : GlobalTheory.HAtBasis.isLattice_of_basisAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:55:18.849149+00:00
-- url     : https://prove2.me/theorems/4e097c59-ddc4-570c-bf08-0087e776177f
-- title:
--   HAt Basis: is Lattice of basis At
-- statement:
--   The HAt Basis construction uses the is Lattice of basis At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDenOfValLeOne.lean#L20-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDenOfValLeOne.lean#L20-L56

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapEqOfMemNabStd
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
import Definitions.hex_3a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemNabStdOfDetMulIntegral
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
open GlobalTheory GlobalTheory.HAtBasis
variable {K : Type} [Field K] [NumberField K]
open NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HAtBasis.isLattice_of_basisAt {n : ℕ} (w : HeightOneSpectrum (𝓞 K))
    {M : Submodule (𝓞 K) (Fin n → K)} (hM : M.FG)
    {B : GL (Fin n) K} (hB : _root_.Formalism.L2.DIV.IsBasisAt w M B) : Submodule.IsLattice K M := by sorry
