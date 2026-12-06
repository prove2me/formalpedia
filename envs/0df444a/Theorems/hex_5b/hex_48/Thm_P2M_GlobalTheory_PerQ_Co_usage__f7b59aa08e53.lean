-- Prove2me | Theorems.hex_5b.hex_48.Thm_P2M_GlobalTheory_PerQ_Co_usage__f7b59aa08e53
-- name    : P2M_GlobalTheory_PerQ_Co_usage__f7b59aa08e53
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:43:15.143614+00:00
-- url     : https://prove2.me/theorems/5b4885fd-460e-5dc8-a238-7b4f7df1a861
-- title:
--   P2 M Global Theory Per Q Co usage  f7b59aa08e53: P2 M Global Theory Per Q Co usage  f7b59aa08e53
-- statement:
--   The P2 M Global Theory Per Q Co usage  f7b59aa08e53 construction uses the P2 M Global Theory Per Q Co usage  f7b59aa08e53 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalBasisRepLatticeIntegralCoordsSpec.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LocalBasisRepLatticeIntegralCoordsSpec.lean#L8-L29

import Definitions.hex_3a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoP
import Definitions.hex_1a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalBasisSnocOfLocalBasisStatement
import Definitions.hex_30.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalBasisRepLatticeIntegralCoordsSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Co

theorem P2M_GlobalTheory_PerQ_Co_usage__f7b59aa08e53 : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (u : B.Word) (a : I.ι) (w : B.places.Pl) (c : (I.perIn u a).S'.Cl), Formalism.L2.Forms.IsLocBasis (B.places.resChar w) ((I.perIn u a).S'.Lsh c.1 ((I.perIn u a).S'.rep c) : Set _) (GlobalTheory.PerQ.Co.bP I u a w c) ∧ (∀ x, iniH (N_m_succ B.R) (((GlobalTheory.PerQ.Co.bM I u a w c : GL (Fin (B.R.N B.R.m)) B.fields.E) : Matrix (Fin (B.R.N B.R.m)) (Fin (B.R.N B.R.m)) B.fields.E) *ᵥ x) = ((GlobalTheory.PerQ.Co.bP I u a w c : GL (Fin (B.R.N B.R.m - 1)) B.fields.E) : Matrix _ _ B.fields.E) *ᵥ iniH (N_m_succ B.R) x) ∧ (∀ x, (I.perIn u a).tz * (((GlobalTheory.PerQ.Co.bM I u a w c : GL (Fin (B.R.N B.R.m)) B.fields.E) : Matrix (Fin (B.R.N B.R.m)) (Fin (B.R.N B.R.m)) B.fields.E) *ᵥ x) (Br.iL (N_m_succ B.R)) = x (Br.iL (N_m_succ B.R))) ∧ Formalism.L2.Forms.IsLocBasis (B.places.resChar w) (((I.chIn u a).S B.R.m).Lsh (I.perIn u a).b0 ((I.perIn u a).tilPt c) : Set _) (GlobalTheory.PerQ.Co.bM I u a w c) := by sorry

alias «GlobalTheory».«PerQ».«Co».«usage₉» := P2M_GlobalTheory_PerQ_Co_usage__f7b59aa08e53
