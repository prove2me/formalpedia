-- Prove2me | Theorems.hex_c8.hex_87.Thm_Formalism_UG_P_GL_smul_standard_tuple
-- name    : Formalism.UG.P.GL_smul_standard_tuple
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:28:14.118675+00:00
-- url     : https://prove2.me/theorems/c8871642-630b-42a6-afbd-79f8f93dacb5
-- title:
--   P: GL smul standard tuple
-- statement:
--   The P construction uses the GL smul standard tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/TjcosetsFF.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/TjcosetsFF.lean#L40-L44

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ad.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_TjcosetsFF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.UG Formalism.UG.P
variable {𝔽 : Type} [Field 𝔽]

theorem Formalism.UG.P.GL_smul_standard_tuple (n j : ℕ) (g : GL (Fin n) 𝔽) :
    (g • (standardBasisTuple n j : TjcosetsFr (n - j) n 𝔽)) =
      fun i => (g : Matrix (Fin n) (Fin n) 𝔽).col (tjcosets_idx n j i) := by sorry
