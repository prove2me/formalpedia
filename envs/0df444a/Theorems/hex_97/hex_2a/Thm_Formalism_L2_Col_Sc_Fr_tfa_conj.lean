-- Prove2me | Theorems.hex_97.hex_2a.Thm_Formalism_L2_Col_Sc_Fr_tfa_conj
-- name    : Formalism.L2.Col.Sc.Fr.tfa_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:34:20.51268+00:00
-- url     : https://prove2.me/theorems/972a5214-d2d5-5e3b-adff-14450e2421fe
-- title:
--   Fr: tfa conj
-- statement:
--   The Fr construction uses the tfa conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFrA.lean#L43-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFrA.lean#L43-L56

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

theorem Formalism.L2.Col.Sc.Fr.tfa_conj {N n : ℕ} (hN : N = n + 1) (f : Sp E n ≃ₗ[E] Sp E n) (g : UF E n) (x : Sp E N) (l : Fin N) :
    (tfaExt hN f)⁻¹ ((extUH hN g).1 (tfaExt hN f x)) l =
      if h : l.1 < n then (f⁻¹ (g.1 (f (fun i : Fin n => x ⟨i.1, by omega⟩)))) ⟨l.1, h⟩ else x l := by sorry
