-- Prove2me | Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
-- name    : Formalism.L2.Col.Deco.Ok.ext_on
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:31:41.769819+00:00
-- url     : https://prove2.me/theorems/6386ce20-a5ab-5af8-8c89-120825b7830f
-- title:
--   Ok: ext on
-- statement:
--   The Ok construction uses the ext on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdLatUnimodular.lean#L652-L678
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdLatUnimodular.lean#L652-L678

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_da.hex_fe.Def_Formalism_HermitianLattices_DualOrthSum
import Definitions.hex_9b.hex_a4.Def_Formalism_HermitianLattices_NeighbourConstruct
import Definitions.hex_c4.hex_72.Def_Formalism_SatakeDualWeyl_StatementB
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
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

theorem Formalism.L2.Col.Deco.Ok.ext_on {d d' : Deco E n ST SG} (hd : d.Ok) (hd' : d'.Ok) (hN : d.N = d'.N)
    (hf : ∀ (P : ST), ∀ x ∈ d.N, d.f P x = d'.f P x)
    (hbe : ∀ (w : SG), ∀ x ∈ d.N, d.be w x = d'.be w x) : d = d' := by sorry
