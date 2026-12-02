-- Prove2me | Theorems.hex_ad.hex_0c.Thm_P2M_Formalism_L2_Pj_abelian__LamLetters_lines_26966aa7cf41
-- name    : P2M_Formalism_L2_Pj_abelian__LamLetters_lines_26966aa7cf41
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:16:48.621459+00:00
-- url     : https://prove2.me/theorems/ad0c48c2-2baa-5b9b-9a89-9091e2a1fd6b
-- title:
--   P2 M Formalism L2 Pj abelian  Lam Letters lines 26966aa7cf41: P2 M Formalism L2 Pj abelian  Lam Letters lines 26966aa7cf41
-- statement:
--   The P2 M Formalism L2 Pj abelian  Lam Letters lines 26966aa7cf41 construction uses the P2 M Formalism L2 Pj abelian  Lam Letters lines 26966aa7cf41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean#L44-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean#L44-L59

import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {D : D7}

theorem P2M_Formalism_L2_Pj_abelian__LamLetters_lines_26966aa7cf41 {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {H : Host E} {l : Level H}
    {c : Coeff l} {nΨ n' f : ℕ} {o : LamObj c nΨ n'} {La logOm : ℝ} (hG : LamObjGood o f La) (L : LamLetters o)
    (hL : L.IsGood) (hdeg : (∀ k, (o.ℓΨ k).ndeg = logOm / 2) ∧ ∀ k, (o.ℓ' k).ndeg = logOm / 2) :
    (∀ k, (L.ℓ k).Good) ∧ ∀ k, (L.ℓ k).ndeg = logOm / 2 := by sorry

alias «Formalism».«L2».«Pj».«abelian₂».«LamLetters».«lines» := P2M_Formalism_L2_Pj_abelian__LamLetters_lines_26966aa7cf41
