-- Prove2me | Theorems.hex_a0.hex_29.Thm_GlobalTheory_Glob_JetChainLin_constr_prod_X
-- name    : GlobalTheory.Glob.JetChainLin.constr_prod_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:34.052578+00:00
-- url     : https://prove2.me/theorems/a0294d42-44cf-5327-83d0-a627a0003efe
-- title:
--   Jet Chain Lin: constr prod X
-- statement:
--   The Jet Chain Lin construction uses the constr prod X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/JetCCompSubst.lean#L56-L66

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_89.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivAt0CompMem
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open scoped ContDiff
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.JetChainLin
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.Glob.JetChainLin.constr_prod_X (cD : ι → ℂ) (G : VCx ι a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G) {n : ℕ}
    (f : Fin n → DVar ι a b) :
    (MvPolynomial.basisMonomials (DVar ι a b) ℂ).constr ℂ (jetC cD G) (∏ i, MvPolynomial.X (f i)) =
      (∏ i, cD (f i).1) * iteratedFDeriv ℂ n G 0 (fun i => coordX (f i)) := by sorry
