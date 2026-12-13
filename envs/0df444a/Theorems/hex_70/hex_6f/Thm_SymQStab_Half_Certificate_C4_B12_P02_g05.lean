-- Prove2me | Theorems.hex_70.hex_6f.Thm_SymQStab_Half_Certificate_C4_B12_P02_g05
-- name    : SymQStab.Half.Certificate.C4_B12_P02_g05
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:34.624257+00:00
-- url     : https://prove2.me/theorems/706f1336-9f84-5fa8-937c-319082c03855
-- title:
--   Exact Check 4 witness trees for B12 P02, group 6
-- statement:
--   The outward-rounded interval checker accepts the fixed witness trees for the listed subrectangles of the compact Cauchy–Schwarz comparison (Appendix F.6). These exact Boolean equalities are used as leaves of the corresponding band cover.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B12_P02.lean#L786-L854

import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

theorem SymQStab.Half.Certificate.C4_B12_P02_g05 :
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36597216 47696385) (.lf 41455254 54011834)) (.spT (.lf 36650825 47626409) (.lf 41515979 53951109))) (.spC (.spT (.lf 36704618 47657758) (.lf 41576913 53910536)) (.spT (.lf 36758411 47607972) (.lf 41637846 53869914)))) (.spC (.spC (.spT (.lf 36812143 47537805) (.lf 41698711 53808900)) (.spT (.lf 36866120 47487849) (.lf 41759853 53768139))) (.spC (.spT (.lf 36920202 47437735) (.lf 41821114 53727238)) (.spT (.lf 36992382 47404998) (.lf 41902876 53706798))))) (.spC (.spC (.spC (.spT (.lf 37046594 47354487) (.lf 41964284 53665522)) (.spT (.lf 37119022 47301128) (.lf 42046326 53624502))) (.spC (.spT (.lf 37173404 47250793) (.lf 42107927 53583431)) (.spT (.lf 37163677 47217832) (.lf 42190249 53562850)))) (.spC (.spC (.spT (.lf 37218312 47187883) (.lf 42252274 53542229)) (.spT (.lf 37291111 47134131) (.lf 42334919 53500906))) (.spC (.spT (.lf 37363909 47101001) (.lf 42417564 53480205)) (.spT (.lf 37418695 47070915) (.lf 42479760 53459473)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37490479 47036264) (.lf 42561253 53437077)) (.spT (.lf 37563774 47002948) (.lf 42644462 53416275))) (.spC (.spT (.lf 37553760 47053060) (.lf 42727833 53395473)) (.spT (.lf 37627179 47019777) (.lf 42811368 53374589)))) (.spC (.spC (.spT (.lf 37700742 47007353) (.lf 42895067 53374589)) (.spT (.lf 37774448 46973939) (.lf 42978928 53353624))) (.spC (.spT (.lf 37848299 46940419) (.lf 43062954 53332576)) (.spT (.lf 37922294 46927922) (.lf 43147143 53332576))))) (.spC (.spC (.spC (.spT (.lf 38014618 46912051) (.lf 43252187 53332297)) (.spT (.lf 38088938 46878359) (.lf 43336747 53311157))) (.spC (.spT (.lf 38163403 46865783) (.lf 43421472 53311157)) (.spT (.lf 38256667 46850032) (.lf 43527585 53311157)))) (.spC (.spC (.spT (.lf 38331562 46837424) (.lf 43612799 53311199)) (.spT (.lf 38406501 46803451) (.lf 43698064 53289883))) (.spC (.spT (.lf 38500341 46787603) (.lf 43804832 53289883)) (.spT (.lf 38575610 46774891) (.lf 43890472 53289883))))))) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 60657792 78979752) (.lf 70264230 91605356)) (.spT (.lf 60954843 79124917) (.lf 70608325 91536537))) (.spC (.spT (.lf 61222975 79070050) (.lf 70918922 91536267)) (.spT (.lf 61522647 79009031) (.lf 71266053 91536267)))) (.spC (.spC (.spT (.lf 61793557 78953187) (.lf 71579867 91535586)) (.spT (.lf 61815192 78926623) (.lf 71930405 91570639))) (.spC (.spT (.lf 62117618 78900161) (.lf 72282319 91606037)) (.spT (.lf 62452238 78867114) (.lf 72671695 91641435))))) (.spC (.spC (.spC (.spT (.lf 62758194 78837541) (.lf 73027716 91674445)) (.spT (.lf 63096099 78839915) (.lf 73420915 91745935))) (.spC (.spT (.lf 63404612 78849003) (.lf 73779912 91818128)) (.spT (.lf 63922163 78989999) (.lf 74213486 91890390)))) (.spC (.spC (.spT (.lf 64233896 79143879) (.lf 74575408 91961527)) (.spT (.lf 64464493 79141599) (.lf 75013229 92034497))) (.spC (.spT (.lf 64780254 79225677) (.lf 75380659 92181728)) (.spT (.lf 65160941 79223370) (.lf 75823641 92255558)))))) = true) := by sorry
