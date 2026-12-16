-- Prove2me | Theorems.hex_b2.hex_f6.Thm_GlobalTheory_T_couplingCoset_reduction_fixed_iff_residues
-- name    : GlobalTheory.T.couplingCoset_reduction_fixed_iff_residues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:02.495835+00:00
-- url     : https://prove2.me/theorems/b2f62977-c5ef-5212-a0d6-76e6bee8eadf
-- title:
--   T: coupling Coset reduction fixed iff residues
-- statement:
--   The T construction uses the coupling Coset reduction fixed iff residues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CouplingCosetReductionFixedIffResiduesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CouplingCosetReductionFixedIffResiduesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetReductionFixedIffResidues
import Mathlib
import Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIffRead
import Definitions.hex_fb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetReductionFixedIffResiduesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.couplingCoset_reduction_fixed_iff_residues : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ}, j + 1 = R.m → ∀ (p p' : PtAt R sel mu cst u j) (h : GLG X.E (R.N j) Pr.vGs), p'.1.1 = ((1 : UF X.E (R.N j)), h, (1 : GLQ X.E (R.N j) (QE sel (mu : Chr X.F X.E X.K)))) • p.1.1 → p'.1.2 = p.1.2 → ∀ (P : rowSG Pr sel mu) (hP : P.1 ∈ Pr.vGs), GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance.DegOneUnram P.1 → (cosetIn p' P = cosetIn p P ↔ ((h ⟨P.1, hP⟩ : GL (Fin (R.N j)) (𝓞 X.E ⧸ P.1.asIdeal)) : Matrix (Fin (R.N j)) (Fin (R.N j)) (𝓞 X.E ⧸ P.1.asIdeal)) *ᵥ GlobalTheory.Mem.Col2.TypeRead.cvec p P = GlobalTheory.Mem.Col2.TypeRead.cvec p P) := by sorry
