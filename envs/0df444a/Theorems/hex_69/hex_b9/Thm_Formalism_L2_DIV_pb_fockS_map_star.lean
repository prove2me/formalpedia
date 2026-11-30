-- Prove2me | Theorems.hex_69.hex_b9.Thm_Formalism_L2_DIV_pb_fockS_map_star
-- name    : Formalism.L2.DIV.pb_fockS_map_star
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:13:17.483074+00:00
-- url     : https://prove2.me/theorems/69b90613-cc22-5344-9097-8537ca2f8c1d
-- title:
--   DIV: pb fock S map star
-- statement:
--   The DIV construction uses the pb fock S map star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L237-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L237-L242

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [StarRing K]

theorem Formalism.L2.DIV.pb_fockS_map_star {σ : Type} (f g : MvPolynomial σ K) :
    fockS (MvPolynomial.map (starRingEnd K) f) g = fockB f g := by sorry
