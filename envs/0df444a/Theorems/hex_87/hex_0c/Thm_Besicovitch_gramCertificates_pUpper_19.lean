-- Prove2me | Theorems.hex_87.hex_0c.Thm_Besicovitch_gramCertificates_pUpper_19
-- name    : Besicovitch.gramCertificates_pUpper_19
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:45.494339+00:00
-- url     : https://prove2.me/theorems/870c3704-94fd-58df-affc-0ab4fb9e2b71
-- title:
--   Besicovitch: gram Certificates p Upper 19
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L535-L536
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L535-L536

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_19 :
    (gramCertificates 19).pUpper = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_19
