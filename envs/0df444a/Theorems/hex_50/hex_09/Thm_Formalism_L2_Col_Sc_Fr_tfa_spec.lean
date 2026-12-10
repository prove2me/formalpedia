-- Prove2me | Theorems.hex_50.hex_09.Thm_Formalism_L2_Col_Sc_Fr_tfa_spec
-- name    : Formalism.L2.Col.Sc.Fr.tfa_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:34:20.554706+00:00
-- url     : https://prove2.me/theorems/500945c3-fdc5-58c2-b253-2572719be04e
-- title:
--   Fr: tfa spec
-- statement:
--   The Fr construction uses the tfa spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFrA.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFrA.lean#L31-L41

import Definitions.hex_6d.hex_7e.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAlt
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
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
open Formalism Formalism.L2 Formalism.L2.Col Formalism.L2.Col.Sc Formalism.L2.Col.Sc.Fr
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.Sc.Fr.tfa_spec {SG : Finset (HeightOneSpectrum (𝓞 E))} {ST : Finset (HeightOneSpectrum (𝓞 E))} {N n : ℕ} (hN : N = n + 1) (pi : 𝓞 E)
    (d : DecoSet E n ∅ SG) (hOk : (d.1.til (ST := ST) pi).Ok) (w : SG) (x : Sp E N) :
    tfaExt hN (d.1.liftFr w) x ∈ localization₂ w.1.asIdeal (DecoSet.tilH (ST := ST) hN pi d).1.N ↔ x ∈ stdAt E N w.1 := by sorry
