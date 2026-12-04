-- Prove2me | Theorems.hex_b4.hex_37.Thm_Formalism_FourierDecayAlt_P5_HerA_formInt_of_cls
-- name    : Formalism.FourierDecayAlt.P5.HerA.formInt_of_cls
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:09:02.221254+00:00
-- url     : https://prove2.me/theorems/b4375759-21d1-5210-ac93-d9a381971fc6
-- title:
--   Her A: form Int of cls
-- statement:
--   The Her A construction uses the form Int of cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferWordEntriesMem.lean#L132-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferWordEntriesMem.lean#L132-L150

import Definitions.hex_8f.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMemOfKappa
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Fr
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P5.HerA.formInt_of_cls (P : M.Par) (z z' : Fin (2 * P.r + P.k + 1) → ℂ) (π : Mx P.k P.r → (Wp →L[ℂ] Wp))
    (π' : Mx P.k P.r → (Wq →L[ℂ] Wq)) (μ : Measure (Mt P.k P.r))
    (L : R.LevelData (Pr (RadSp P.k P.r z z' π π')) P.r) (st : Fr.Start (Pr (RadSp P.k P.r z z' π π')))
    (K : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')) (l0 : ℕ)
    (U : Fin (P.r + 1) → Submodule ℂ (RadSp P.k P.r z z' π π')) (hK : ∀ i, K i ≤ U i)
    (hI : ∀ i, IntLevOn μ i (U i))
    (hQ : ∀ i, ∀ Y : ℂ, star Y = Y → ∀ a b, st.QQ Y a b ∈ presAlg (U i))
    (hS : ∀ (i : Fin (P.r + 1)) (l : Fin P.r), i.val ≤ l.val →
      L.p l ∈ presAlg (U i) ∧ L.c l ∈ presAlg (U i) ∧ L.ci l ∈ presAlg (U i)) :
    FormInt S P z z' π π' μ L st l0 K := by sorry
