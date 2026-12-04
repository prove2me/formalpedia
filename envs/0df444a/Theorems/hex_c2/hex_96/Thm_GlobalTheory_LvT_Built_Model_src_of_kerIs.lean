-- Prove2me | Theorems.hex_c2.hex_96.Thm_GlobalTheory_LvT_Built_Model_src_of_kerIs
-- name    : GlobalTheory.LvT.Built.Model.src_of_kerIs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:39.25904+00:00
-- url     : https://prove2.me/theorems/c296e32e-becf-51e1-bb95-ef998be611e8
-- title:
--   Model: src of ker Is
-- statement:
--   The Model construction uses the src of ker Is property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L192-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsAboveNe.lean#L192-L198

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
variable {D : D7} {u : D.what₂.Word} {B : Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}

theorem GlobalTheory.LvT.Built.Model.src_of_kerIs {sp' : Split (B.J.A (i + 1)) B.J.T} {M' : PtModel B.ch (i + 1)} (R : B.Real i sp M)
    (R' : B.Real (i + 1) sp' M') (K : KerPt M M') (k : B.Ker i) (h : Dat.KerIs R R' K k) (b b') (g : (B.I.S i).G b) (d d') (F : B.V i)
    (y : M.Val) (hy : y.1 = B.ev i F) :
    B.ev (i + 1) (k b b' (g • d) d' ((B.I.S i).rho B.emb (B.lam i) b g F)) = B.ev (i + 1) (k b b' d d' F) := by sorry
