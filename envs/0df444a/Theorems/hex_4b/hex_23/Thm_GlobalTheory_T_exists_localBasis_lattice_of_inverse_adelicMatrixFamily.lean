-- Prove2me | Theorems.hex_4b.hex_23.Thm_GlobalTheory_T_exists_localBasis_lattice_of_inverse_adelicMatrixFamily
-- name    : GlobalTheory.T.exists_localBasis_lattice_of_inverse_adelicMatrixFamily
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:00:03.420944+00:00
-- url     : https://prove2.me/theorems/4b23868f-92b9-58b6-bd45-cd977292a96f
-- title:
--   T: exists local Basis lattice of inverse adelic Matrix Family
-- statement:
--   The T construction uses the exists local Basis lattice of inverse adelic Matrix Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalBasisLatticeOfInverseAdelicMatrixFamiStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalBasisLatticeOfInverseAdelicMatrixFamiStatement.lean#L11-L12

import Mathlib
import Definitions.hex_fd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisLatticeOfInverseAdelicMatrixFami
import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Definitions.hex_97.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisLatticeOfInverseAdelicMatrixFamiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_localBasis_lattice_of_inverse_adelicMatrixFamily : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A : HeightOneSpectrum (𝓞 K) → Matrix (Fin n) (Fin n) K), IsAdelic A → ∀ P : HeightOneSpectrum (𝓞 K), ∃ s : 𝓞 K, s ∉ P.asIdeal ∧ GlobalTheory.PtDeg.LocBasis P (locLat A) (fun j => (s : K) • ((A P)⁻¹ *ᵥ (Pi.single j 1 : Fin n → K))) := by sorry
