-- Prove2me | Theorems.hex_49.hex_7d.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_DFD_smul_sub_eq_smul_add
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.DFD.smul_sub_eq_smul_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:44:17.169378+00:00
-- url     : https://prove2.me/theorems/497d33ff-0544-50cd-84f9-45af8a4bf55b
-- title:
--   DFD: smul sub eq smul add
-- statement:
--   The DFD construction uses the smul sub eq smul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DfdPsZero.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DfdPsZero.lean#L13-L25

import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_2e.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LemGBInImgIff
import Definitions.hex_35.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_AlgebraMapMemInvariants
import Definitions.hex_4e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_PpLeHLD
import Definitions.hex_11.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DfdPsZero
import Theorems.hex_d8.hex_df.Thm_Formalism_MainNotions_LiftingTheory_GammaEquationHypotheses_P1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.DFD
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.DFD.smul_sub_eq_smul_add {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Lk' Lk L0 Lκ0 Ls G X Ec Q U' P1 P2 FΛ S Φ Rr C1 C2 f₂ : R) (e1 e2 e3 n2v z : M)
    (hL0 : L0 = Lκ0 * Lk) (hG : G = P1 * P2 * FΛ) (hC1 : C1 = Lk' * Lk * FΛ * U' * P1)
    (hC2 : C2 = X * (P1 * P2 * Rr)) (hz : z = FΛ • e2)
    (h2 : Lk' • (Lk • e1 - Ls • e3) = Φ • e2) (h1 : n2v = S • e1)
    (h4 : P1 * (Lκ0 * f₂ - Ec * X) = Ec * Q * U') (h5 : P1 * S = P2)
    (h6 : Ec • e1 = e1) (h7 : Φ = Q * Rr) :
    (Lk' * G) • (L0 • (f₂ • e1) - Ls • (X • e3)) = Q • (C1 • n2v + C2 • z) := by sorry
