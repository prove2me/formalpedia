-- Prove2me | Theorems.hex_b9.hex_a0.Thm_P2M_Formalism_BasicNotions_LatCmp_length_quotient_ne_top__f4300bdd3fbf
-- name    : P2M_Formalism_BasicNotions_LatCmp_length_quotient_ne_top__f4300bdd3fbf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:55:38.184418+00:00
-- url     : https://prove2.me/theorems/b9a0d373-f40f-5e81-a7b7-b9a983c72570
-- title:
--   P2 M Formalism Basic Notions Lat Cmp length quotient ne top  f4300bdd3fbf: P2 M Formalism Basic Notions Lat Cmp length quotient ne top  f4300bdd3fbf
-- statement:
--   The P2 M Formalism Basic Notions Lat Cmp length quotient ne top  f4300bdd3fbf construction uses the P2 M Formalism Basic Notions Lat Cmp length quotient ne top  f4300bdd3fbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1196-L1224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1196-L1224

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

theorem P2M_Formalism_BasicNotions_LatCmp_length_quotient_ne_top__f4300bdd3fbf {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) (hv : c.VramDef Y)
    (u : D.what₂.Word) (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
    [IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf] :
    Module.length (D.gat u w hg).O (↥((D.gat u w hg).M ⊓ Y.Vram u w hg) ⧸
      (NP X Y K u w hg).comap ((D.gat u w hg).M ⊓ Y.Vram u w hg).subtype) ≠ ⊤ := by sorry

alias «Formalism».«BasicNotions».«LatCmp».«length_quotient_ne_top₂» := P2M_Formalism_BasicNotions_LatCmp_length_quotient_ne_top__f4300bdd3fbf
