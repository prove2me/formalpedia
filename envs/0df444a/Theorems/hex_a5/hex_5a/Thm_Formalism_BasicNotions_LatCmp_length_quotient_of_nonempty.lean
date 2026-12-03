-- Prove2me | Theorems.hex_a5.hex_5a.Thm_Formalism_BasicNotions_LatCmp_length_quotient_of_nonempty
-- name    : Formalism.BasicNotions.LatCmp.length_quotient_of_nonempty
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:39.844595+00:00
-- url     : https://prove2.me/theorems/a55a175c-a0aa-5b3f-be95-b18c0a68289a
-- title:
--   Lat Cmp: length quotient of nonempty
-- statement:
--   The Lat Cmp construction uses the length quotient of nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1061-L1116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1061-L1116

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7} (c : LatCmp D)

theorem Formalism.BasicNotions.LatCmp.length_quotient_of_nonempty {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) (hNu : DV.NuDef D L)
    (hv : c.VramDef Y) (hs : c.NuServedDef X Y K) (hd : c.NPDesc X Y K) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf]
    (hVV : VV X K (aL L) (bL L) (D.what₂.places.resChar w) ≠ ∅)
    (hfin : Module.length (D.gat u w hg).O (↥((D.gat u w hg).M ⊓ Y.Vram u w hg) ⧸
      (NP X Y K u w hg).comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype) ≠ ⊤) :
    ∃ l : ℕ, Module.length (D.gat u w hg).O (↥((D.gat u w hg).M ⊓ Y.Vram u w hg) ⧸
          (NP X Y K u w hg).comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype) = l ∧
      (l : ℝ) = (L.lenMN u w : ℝ) * vUnit (D.gat u w hg) := by sorry
