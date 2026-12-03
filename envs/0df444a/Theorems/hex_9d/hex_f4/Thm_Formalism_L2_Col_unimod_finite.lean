-- Prove2me | Theorems.hex_9d.hex_f4.Thm_Formalism_L2_Col_unimod_finite
-- name    : Formalism.L2.Col.unimod_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:58.168816+00:00
-- url     : https://prove2.me/theorems/9df46bb2-ad48-59fd-bf62-5e5b2844e75e
-- title:
--   Col: unimod finite
-- statement:
--   The Col construction uses the unimod finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L62-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L62-L118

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

theorem Formalism.L2.Col.unimod_finite (hE : PosStar E) (n : ℕ) :
    ∃ s : Finset (Submodule (𝓞 E) (Sp E n)),
      (∀ N ∈ s, Submodule.IsLattice E N ∧ IsUnimodular (hStd E n) N) ∧
      ∀ M, Submodule.IsLattice E M → IsUnimodular (hStd E n) M →
        ∃ N ∈ s, ∃ g ∈ UF E n, gmap g N = M := by sorry
