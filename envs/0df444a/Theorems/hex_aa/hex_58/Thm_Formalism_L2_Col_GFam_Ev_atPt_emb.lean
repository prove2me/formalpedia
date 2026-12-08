-- Prove2me | Theorems.hex_aa.hex_58.Thm_Formalism_L2_Col_GFam_Ev_atPt_emb
-- name    : Formalism.L2.Col.GFam.Ev.atPt_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T00:04:27.384747+00:00
-- url     : https://prove2.me/theorems/aa585999-2380-5d04-a855-7d9fcc4f3313
-- title:
--   Ev: at Pt emb
-- statement:
--   The Ev construction uses the at Pt emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamEv.lean#L101-L103

import Mathlib
import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_a9.hex_8a.Def_Formalism_LocalToGlobal_Columns_GFamEv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GFam.Ev
variable {F : GFam K} {σ : K →+* ℂ} (E : F.Ev σ)

theorem Formalism.L2.Col.GFam.Ev.atPt_emb (φ : F.Forms) (p : F.Pt) :
    E.atPt p (E.emb φ) = E.ev (((φ p.1 : (F.mem p.1).EqFun) : F.D p.1 → F.V) p.2) := by sorry
