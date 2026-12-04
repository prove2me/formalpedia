-- Prove2me | Theorems.hex_b9.hex_09.Thm_Formalism_L2_Col_DecoSet_locP_LshKer_up
-- name    : Formalism.L2.Col.DecoSet.locP_LshKer_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:41:55.820145+00:00
-- url     : https://prove2.me/theorems/b90941f7-4006-5333-bf2e-a410da3f67bf
-- title:
--   Deco Set: loc P Lsh Ker up
-- statement:
--   The Deco Set construction uses the loc P Lsh Ker up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BtExistsSmulLeOfFg.lean#L172-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BtExistsSmulLeOfFg.lean#L172-L181

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {d : Deco E n ST SG} {a : 𝓞 E}

theorem Formalism.L2.Col.DecoSet.locP_LshKer_up {d d' : DecoSet E n ST SG} {P : ST} {q : 𝓞 E} (hP : MoveHyp ST SG P)
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) (ha : SepElt ST a) (h : d' ∈ d.upSet P q) (Q : ST) :
    localization₂ Q.1.asIdeal (d'.1.LshKer P) = localization₂ Q.1.asIdeal d.1.Lsh := by sorry
