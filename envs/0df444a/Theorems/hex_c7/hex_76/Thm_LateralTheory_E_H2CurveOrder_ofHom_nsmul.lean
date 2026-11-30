-- Prove2me | Theorems.hex_c7.hex_76.Thm_LateralTheory_E_H2CurveOrder_ofHom_nsmul
-- name    : LateralTheory.E.H2CurveOrder.ofHom_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:59:31.869135+00:00
-- url     : https://prove2.me/theorems/c7765664-cea8-56ca-82a8-63a6645647c9
-- title:
--   H2 Curve Order: of Hom nsmul
-- statement:
--   The H2 Curve Order construction uses the of Hom nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean#L28-L31

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.ofHom_nsmul {K L : Cx ℤ} (f : K ⟶ L) (q : ℕ) : Cochain.ofHom (q • f) = q • Cochain.ofHom f := by sorry
