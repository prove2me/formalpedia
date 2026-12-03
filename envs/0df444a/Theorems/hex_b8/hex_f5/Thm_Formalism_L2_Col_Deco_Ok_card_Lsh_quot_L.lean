-- Prove2me | Theorems.hex_b8.hex_f5.Thm_Formalism_L2_Col_Deco_Ok_card_Lsh_quot_L
-- name    : Formalism.L2.Col.Deco.Ok.card_Lsh_quot_L
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:51:02.521757+00:00
-- url     : https://prove2.me/theorems/b8f59193-bc3e-5e17-9cf4-297cec1a5700
-- title:
--   Ok: card Lsh quot L
-- statement:
--   The Ok construction uses the card Lsh quot L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L2396-L2402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L2396-L2402

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.Ok.card_Lsh_quot_L {d : Deco E n ST SG} (hd : d.Ok)
    (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nat.card (d.Lsh ⧸ d.L.submoduleOf d.Lsh) = ∏ P : ST, Nat.card (𝓞 E ⧸ P.1.asIdeal) ^ 2 := by sorry
