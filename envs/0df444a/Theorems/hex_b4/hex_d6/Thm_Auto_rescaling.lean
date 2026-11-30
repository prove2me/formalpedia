-- Prove2me | Theorems.hex_b4.hex_d6.Thm_Auto_rescaling
-- name    : Auto.rescaling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:31.036078+00:00
-- url     : https://prove2.me/theorems/b4d65bf3-e631-432b-aa1e-eab66e5faf7a
-- title:
--   Auto: rescaling
-- statement:
--   **Lemma (Rescaling).**
--
--   Let $\phi\in L^1(\mathbb{R})$.
--
--   For all $r,q,\lambda>0$,
--
--   $$
--   \|A_t({\phi_{(\lambda)}})\|_{V_{r,J}(t\in (0,\infty); L^q)} =  \|A_t({\phi})\|_{V_{r,J}(t\in
--   (0,\infty); L^q)}.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L81-L147
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L81-L147

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.rescaling {n : ℕ} (phi : ℝ → ℝ) (_hphi : Integrable phi)
    (f : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (r : ℝ) (J : ℕ) (lambda : ℝ) (hlambda : 0 < lambda) :
    aux_twistedVariation (aux_oneRescaled lambda phi) f 2 r J =
      aux_twistedVariation phi f 2 r J := by sorry
