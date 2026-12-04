-- Prove2me | Theorems.hex_91.hex_d0.Thm_P2M_Formalism_L2_Col_heckeD_op_apply__e8dabbb280e1
-- name    : P2M_Formalism_L2_Col_heckeD_op_apply__e8dabbb280e1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:15.373162+00:00
-- url     : https://prove2.me/theorems/91d0ddb6-6a62-537e-a626-a77fb67f4ca3
-- title:
--   P2 M Formalism L2 Col hecke D op apply  e8dabbb280e1: P2 M Formalism L2 Col hecke D op apply  e8dabbb280e1
-- statement:
--   The P2 M Formalism L2 Col hecke D op apply  e8dabbb280e1 construction uses the P2 M Formalism L2 Col hecke D op apply  e8dabbb280e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L280-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeInertComm.lean#L280-L283

import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_95.hex_1c.Def_Formalism_LocalToGlobal_Columns_HeckeInertComm
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {S : GSD K}

theorem P2M_Formalism_L2_Col_heckeD_op_apply__e8dabbb280e1 (c : DecoPts S E n ST SG) (P : Ideal (𝓞 E)) (i : ℕ) (φ : S.EqFun) (d : S.D) :
    (((heckeD c P i).op φ : S.EqFun) : S.D → S.V) d =
      ∑ e ∈ ((c.pts d).heckeNb P i).map c.pts.symm.toEmbedding, (φ : S.D → S.V) e := by sorry

alias «Formalism».«L2».«Col».«heckeD_op_apply'» := P2M_Formalism_L2_Col_heckeD_op_apply__e8dabbb280e1
