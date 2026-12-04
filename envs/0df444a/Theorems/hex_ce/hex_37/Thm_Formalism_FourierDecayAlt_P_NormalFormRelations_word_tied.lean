-- Prove2me | Theorems.hex_ce.hex_37.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_word_tied
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.word_tied
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:50:25.390337+00:00
-- url     : https://prove2.me/theorems/ce377aa6-2329-5ca6-a937-72cb56efad46
-- title:
--   Normal Form Relations: word tied
-- statement:
--   The Normal Form Relations construction uses the word tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L116-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/TieRad.lean#L116-L186

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
  {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)}
omit [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.word_tied {X : Q.ActualOps P.k P.r z z' π π'} {μ : Measure (Mt P.k P.r)}
    {L : R.LevelData (Q.Pr (Q.RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Q.Pr (Q.RadSp P.k P.r z z' π π'))}
    {l0 : ℕ} (hD : P5.IsData P z z' π π' X μ L st l0)
    {τ : Q.RadSp P.k P.r z z' π π' →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT)} (hB : BaseTie X τ)
    {Lm : R.LevelData (MA.A P (MA.DQ P)) P.r} (hM : MA.IsModelLevel P (MA.DQ P) Lm) (hMs : Fr.IsStarLevel Lm)
    (hMst : Fr.IsLevelStart Lm (MA.startM P (MA.DQ P) l0))
    {S : Type} [Fintype S] [DecidableEq S] (w : List (Wd.Letter ℂ S)) (hw : Fr.admitted st w)
    (Φ : Q.RadSp P.k P.r z z' π π') (e : Wd.Ix S) :
    τ (P5.act ((Fr.ofWord L st w).F * P5.bTall L w) (Top.firstStateVector Φ) e) = MA.actA P (gM P l0 Lm w e) (τ Φ) := by sorry
